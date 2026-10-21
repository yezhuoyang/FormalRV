(* Opt-in preparation through existing source APIs: progc's front end with one added step, the
   source normalization of non-affine placements (Map_inline), before the pass chain.  It never
   changes progc defaults.  As progc does, it spells every emitted index through the verified
   normal form (Canon_emit) and prints each row in the trace norm the pass chain proves.  The
   normalization is mirrored in Lean by FormalRV/Descent/Passes/MapInline, so a unit pinned there
   (Jacinto2026) is the verified chain's compilation of its inlined source. *)
open Formalrv_compile
open Prog

let () = try
  (* `--ccx`: every Toffoli through one plain |CCZ> (S-CCX), as `progc --ccx`.  `--ccx-open`: the
     same, and also a Toffoli whose window lost its closing quarter to a CX on its target
     (S-CCX-OPEN, `TofPlainOpen`; docs/design/CCZ_SELECTION_PASS.md §8.16), so that every Toffoli
     takes one plain |CCZ>, as a paper that counts one CCZ state per Toffoli does.  `--accx-open`:
     the same windows through one |AutoCCZ> (S-ACCX and S-ACCX-OPEN, `TofAutoOpen`), for a paper
     whose Toffolis use auto-corrected CCZ states, as `progc` compiles GE2021. *)
  let source,target,jones,ccx=match Array.to_list Sys.argv with
    | [_;source;"-o";target] -> source,target,false,None
    | [_;source;"--jones";"-o";target] -> source,target,true,None
    | [_;source;"--ccx";"-o";target] -> source,target,false,Some Pass_select.TofPlain
    | [_;source;"--ccx-open";"-o";target] -> source,target,false,Some Pass_select.TofPlainOpen
    | [_;source;"--accx-open";"-o";target] -> source,target,false,Some Pass_select.TofAutoOpen
    | _ -> failwith "usage: prepare_mapped_qppm SOURCE.prog [--jones | --ccx | --ccx-open | --accx-open] -o OUTPUT.qppm" in
  Option.iter (fun form -> Pass_select.tof_form := form) ccx;
  Canon_emit.enable ();
  Progc.trace_norm_metric := true;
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
  Printf.eprintf "Source elaborated; normalizing call placements.\n%!";
  let f,report=Map_inline.apply ~node_limit:1000000 f in
  Printf.eprintf "Normalized %d calls across %d source nodes.\n%!"
    report.inlined_calls report.visited_nodes;
  check(Prog_check.check_elaborated ~source:expanded f);
  if jones && List.exists (fun g -> g.dname=Jones_toffoli.helper_name) f.fgadgets
    then failwith "generated Jones helper name collides with a source gadget";
  let compile c=Passes.to_ppm(if jones then Jones_toffoli.calls c else c) in
  Printf.eprintf "Source checks passed; compiling logical measurements.\n%!";
  let contents = if report.inlined_calls=0 && not jones then Progc.compile_path source else
    let gs=List.map (fun g -> Progc.{qname=g.dname;qparams=g.dparams;
      qbody=compile g.dbody}) f.fgadgets in
    let gs=if jones then let g,_=Jones_toffoli.helper () in
      gs @ [Progc.{qname=g.gname;qparams=g.gparams;qbody=g.gbody}] else gs in
    let p=List.hd f.fprograms in
    Progc.assemble f (String.split_on_char '\n' expanded) gs
      (compile p.pbody) p.pqubits p.precords p.pname in
  Printf.eprintf "Compiled %d bytes; checking generated syntax and unchanged source.\n%!"
    (String.length contents);
  ignore(Qppm_parse.parse_file contents);
  if Progc.load_prog source<>expanded then failwith "source include closure changed";
  Artifact_io.replace_if_unchanged ~source_path:source ~source_before
    ~target_path:target ~target_before ~contents ();
  Printf.printf "Prepared %s: %d mapped calls inlined (%d visited nodes).\n"
    target report.inlined_calls report.visited_nodes;
  if jones then Printf.printf
    "Jones four-T lowering enabled: prepared helper ancilla and private M records.\n";
  (match ccx with
   | Some Pass_select.TofPlainOpen -> Printf.printf
       "S-CCX and S-CCX-OPEN lowering enabled: each Toffoli through one plain |CCZ>, open windows too.\n"
   | Some Pass_select.TofAutoOpen -> Printf.printf
       "S-ACCX and S-ACCX-OPEN lowering enabled: each Toffoli through one |AutoCCZ>, open windows too.\n"
   | Some _ -> Printf.printf "S-CCX lowering enabled: each Toffoli through one plain |CCZ>.\n"
   | None -> ());
  if report.inlined_calls>0 then Printf.printf
    "Map normalization is mirrored in Lean (Descent/Passes/MapInline); a unit is certified where it is pinned.\n"
with error -> Printf.eprintf "%s\n" (Printexc.to_string error);exit 1
