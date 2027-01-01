open Formalrv_compile

let source =
  "params i\n\
   code surface d=1\n\
   witness i=0\n\
   gadget probe(offset):\n\
  \  for i <= i < i+2:\n\
  \    measure Z data[offset+i] -> c[i]\n\
   program[q: 4, c: 4]:\n\
  \  probe(0)\n"

let input = Qppm_parse.parse_file source
let code = Code.of_name "surface" 1

(* A gadget's loop is bounded by a program parameter of the binder's own name. *)
let () =
  let target = (Rules1.compile code input).file in
  let listing = Sys_statevector.compile ~point:[ ("i", 0) ] target in
  if not (List.exists (fun (g : Sys_ast.gadget) -> g.gname = "probe") listing.gadgets) then
    failwith "the gadget is not in the listing";
  if Array.length Sys.argv = 3 && Sys.argv.(1) = "--export" then begin
    let write name text = Artifact_io.write_file (Filename.concat Sys.argv.(2) name) text in
    write "nested.qppm" source;
    write "nested.qec"
      (Qec_print.render target ^ "\n" ^ Qec_print.counts_pretty (Qec_print.count_file target) ^ "\n");
    write "Source.lean"
      ("import FormalRV.QParamQEC.Syntax\n\nnamespace FormalRV.Examples.AutomaticRenaming\n"
     ^ "def originalSource : FormalRV.QParamQEC.Syntax.SourceFile :=\n  " ^ Lean_export.serialize_source input
     ^ "\n\ndef renamedSource : FormalRV.QParamQEC.Syntax.SourceFile :=\n  "
      ^ Lean_export.serialize_source (Qppm_hygiene.normalize input)
      ^ "\nend FormalRV.Examples.AutomaticRenaming\n")
  end;
  print_endline "compiled renaming: a loop bounded by a parameter of its binder's name compiles in a gadget"
