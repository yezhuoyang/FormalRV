(* The authored programs of examples/multicode under their literal layouts: the chain prints R1's bytes, carries no
   conjunct, and gives every unshifted call of a Global gadget the data base 0. *)

open Formalrv_compile
open Gexpr
open Qec_ast
open Layout_fixtures

let () =
  (* Literal layouts: the chain's bytes are R1's on the authored multicode examples. *)
  List.iter
    (fun (name, layout_name) ->
      let read file = read_file ("../../../examples/multicode/" ^ file) in
      let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
      let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
      let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
      let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
      let chain = Qec_print.render (Lower_passes.compile ~layout:lay code src).Rules1.file in
      let r1 = Qec_print.render (Rules1.compile ~layout:lay code src).Rules1.file in
      check ("chain equals R1 on examples/multicode/" ^ name) (chain = r1))
    [ ("measurement", "measurement"); ("transfer", "transfer"); ("streaming", "transfer") ];
  (* literal layouts: nothing to carry, so their bytes are unchanged *)
  List.iter
    (fun (name, layout_name) ->
      let read file = read_file ("../../../examples/multicode/" ^ file) in
      let src = Qppm_parse.parse_file (read (name ^ ".qppm")) in
      let lay = Code_layout.parse ~declared:src.Qppm_ast.codes_decl (read (layout_name ^ ".layout")) in
      let cname, d = match src.Qppm_ast.code_decl with Some x -> x | None -> ("surface", 3) in
      let code = Code.resolve ~declared:src.Qppm_ast.codes_decl cname d in
      let file = (Lower_passes.compile ~layout:lay code src).Rules1.file in
      check
        ("a literal layout carries no conjunct: " ^ name)
        (List.for_all (fun g -> g.grequires = []) file.gadgets);
      (* L4's zeroB: every unshifted call the chain prints for a Global callee has data base `0` *)
      let placements = Data_footprint.assign lay src.Qppm_ast.gadgets src.Qppm_ast.prog_body in
      let global_calls =
        List.filter
          (fun (n, _) -> placements n = Data_footprint.Global)
          (calls file.body @ List.concat_map (fun g -> calls g.gbody) file.gadgets)
      in
      Printf.printf "examples/multicode/%s: %d call(s) to Global gadgets, data bases %s\n" name
        (List.length global_calls)
        (String.concat ", " (List.map (fun (n, a) -> n ^ ":" ^ pp (List.hd a)) global_calls));
      check
        ("every Global call prints data base 0: " ^ name)
        (List.for_all (fun (_, args) -> List.hd args = Lit 0) global_calls))
    [ ("measurement", "measurement"); ("transfer", "transfer"); ("streaming", "transfer") ]
