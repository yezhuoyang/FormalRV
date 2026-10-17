(* Opt-in preparation through existing source APIs. This driver adds an
   explicitly uncertified normalization step; it never changes progc defaults. *)
open Formalrv_compile
open Prog

let () = try
  let source,target=match Array.to_list Sys.argv with
    | [_;source;"-o";target] -> source,target
    | _ -> failwith "usage: prepare_mapped_qppm SOURCE.prog -o OUTPUT.qppm" in
  if not(Filename.check_suffix source ".prog" && Filename.check_suffix target ".qppm")
  then failwith "expected .prog source and .qppm output";
  let source_before=Artifact_io.read_file source in
  let expanded=Progc.load_prog source in
  let target_before=Artifact_io.read_optional target in
  let f=Prog.parse_file expanded in
  let f={f with fpreamble=Prog.header_preamble(String.split_on_char '\n' source_before)} in
  let check diagnostics = match Prog_check.errors diagnostics with
    | [] -> () | ds -> failwith(String.concat "; " (List.map Prog_check.diag_string ds)) in
  check(Prog_check.check_file ~source:expanded f);
  if List.length f.fprograms<>1 then failwith "exactly one source program is required";
  let f=Progc.elaborate f in
  let f,report=Map_inline.apply f in
  check(Prog_check.check_elaborated ~source:expanded f);
  let contents = if report.inlined_calls=0 then Progc.compile_path source else
    let gs=List.map (fun g -> Progc.{qname=g.dname;qparams=g.dparams;
      qbody=Passes.to_ppm g.dbody}) f.fgadgets in
    let p=List.hd f.fprograms in
    Progc.assemble f (String.split_on_char '\n' expanded) gs
      (Passes.to_ppm p.pbody) p.pqubits p.precords p.pname in
  ignore(Qppm_parse.parse_file contents);
  if Progc.load_prog source<>expanded then failwith "source include closure changed";
  Artifact_io.replace_if_unchanged ~source_path:source ~source_before
    ~target_path:target ~target_before ~contents ();
  Printf.printf "Prepared %s: %d mapped calls inlined (%d visited nodes).\n"
    target report.inlined_calls report.visited_nodes;
  if report.inlined_calls>0 then Printf.printf
    "Map normalization has bounded regression checks, not a Lean semantic certificate.\n"
with error -> Printf.eprintf "%s\n" (Printexc.to_string error);exit 1
